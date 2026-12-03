import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

const server = { style: 'color: red; background: red;', color: 'red', removed: 'color: red;' };
const client = { style: 'color: blue; margin: 0px;', color: 'blue', removed: null };

/** the declarations of an inline style, compared by property (the serialization of the attribute is not compared) */
const declarations = (el) => [...el.style].map((p) => `${p}:${el.style.getPropertyValue(p)}`).sort();

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: 'Dynamic style attributes (whole value, interpolated parts, removed with null) and style: directives (also with a custom property, and combined with a style attribute) whose client values differ from the server values are repaired during hydration: each element ends with the declarations that a mount with the client values produces, without a warning, and later updates apply (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	props: { v: server },
	async test({ target, instance, assert, document }) {
		const { hydrate, mount, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const ps = [...d.querySelectorAll('p')];
		const exports = hydrate(Self, { target: d, props: { v: client } });
		flushSync();
		sameNodes(assert, [...d.querySelectorAll('p')], ps);

		const m = document.createElement('div');
		document.body.appendChild(m);
		const mounted = mount(Self, { target: m, props: { v: client } });
		flushSync();
		for (const p of ps) {
			const other = m.querySelector('#' + p.id);
			assert.deepEqual(declarations(p), declarations(other), p.id);
		}
		assert.equal(d.querySelector('#whole').style.color, 'blue');
		assert.equal(d.querySelector('#whole').style.background, '');
		assert.equal(d.querySelector('#parts').style.background, 'blue');
		assert.equal(d.querySelector('#combined').style.color, 'blue');
		assert.equal(d.querySelector('#directive').style.getPropertyValue('--custom'), 'blue');
		assert.equal(d.querySelector('#removed').style.color, '');

		exports.set('green');
		flushSync();
		assert.equal(d.querySelector('#state').style.color, 'green');

		await unmount(exports);
		await unmount(mounted);
		d.remove();
		m.remove();
	}
});
