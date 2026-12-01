import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.nullish"],
	description: "A null or undefined handler does nothing, without warnings in dev mode",
	kind: 'runtime',
	
	compileOptions: { runes: true, dev: true },
	runtimeWarnings: [],
	test({ target, assert, window }) {
		for (const button of target.querySelectorAll('button')) button.click();
		target.querySelector('input').dispatchEvent(new window.FocusEvent('focus'));
		assert.ok(true);
	}
});
