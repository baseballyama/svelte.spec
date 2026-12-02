import { defineTest } from '#harness';

const object = { toString: () => 'client object' };
const server = {
	same: 1, nan: NaN, large: 1e21, yes: true, no: false, ariaHidden: true,
	decimal: '1.0', zero: '-0', ariaChecked: 'False', empty: '', rowindex: 2,
	null: 1, undefined: 1, object: 'server', unicode: 'é', draggable: false
};
const client = {
	same: 1, nan: NaN, large: 1e21, yes: true, no: false, ariaHidden: true,
	decimal: 1, zero: -0, ariaChecked: false, empty: true, rowindex: 3,
	null: null, undefined: undefined, object, unicode: '日本', draggable: false
};
const spread_server = { disabled: true, tabindex: -1, hidden: false };
const spread_client = { disabled: true, tabindex: -1, hidden: true };

const attrs = (el) => [...el.attributes].map((a) => `${a.name}=${a.value}`).sort();

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: 'For attributes with primitive values of many kinds (numbers, NaN, large numbers, booleans, -0, aria attributes, null, undefined, an object with toString, non-ASCII strings) and spread boolean attributes, the hydrated elements end with exactly the attributes and properties that a mount with the client values produces, without a warning (port of hydration/element-attribute-primitives; hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { values: server, spread: spread_server },
	async test({ target, instance, assert, document, warnings }) {
		const { hydrate, mount, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const div = d.querySelector('div');
		const button = d.querySelector('button');
		const exports = hydrate(Self, { target: d, props: { values: client, spread: spread_client } });
		flushSync();
		assert.equal(d.querySelector('div'), div);
		assert.equal(d.querySelector('button'), button);

		const m = document.createElement('div');
		document.body.appendChild(m);
		const mounted = mount(Self, { target: m, props: { values: client, spread: spread_client } });
		flushSync();
		assert.deepEqual(attrs(div), attrs(m.querySelector('div')));
		assert.deepEqual(attrs(button), attrs(m.querySelector('button')));
		assert.equal(button.hidden, true);
		assert.equal(button.disabled, true);
		assert.equal(div.draggable, false);
		assert.equal(div.getAttribute('data-object'), 'client object');
		assert.equal(div.hasAttribute('data-null'), false);
		assert.equal(div.hasAttribute('data-undefined'), false);
		assert.deepEqual(warnings, []);

		await unmount(exports);
		await unmount(mounted);
		d.remove();
		m.remove();
	}
});
