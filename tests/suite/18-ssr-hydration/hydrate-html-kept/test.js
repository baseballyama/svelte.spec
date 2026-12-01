import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.html.kept', 'hydrate.html.update', 'html-tag.hydrate.warning', 'hydrate.html.no-warning'],
	description: 'In development mode, a differing {@html} value keeps the server content and emits hydration_html_changed; an equal value emits nothing; a later change replaces the content (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_html_changed'],
	async test({ target, instance, assert, document, warnings, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const b = d.querySelector('b');
		const exports = hydrate(Self, { target: d, props: { value: '<i>b</i>' } });
		flushSync();
		assert.equal(d.querySelector('b'), b);
		assert.htmlEqual(d.querySelector('div').innerHTML, '<b>a</b>');
		assert.deepEqual(warnings, ['hydration_html_changed']);
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.querySelector('div').innerHTML, '<u>c</u>');
		assert.equal(b.isConnected, false);
		await unmount(exports);
		d.remove();
	}
});
