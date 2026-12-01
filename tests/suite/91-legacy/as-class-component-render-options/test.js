import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.render.options'],
	description: 'The render method of a class returned by asClassComponent passes its transformError and csp options to render: transformError transforms the error shown by a failed snippet, and an invalid csp throws invalid_csp from the call',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_csp',
	testServer({ module, assert }) {
		const result = module.Ctor.render({}, { transformError: (e) => 'transformed ' + e.message });
		assert.htmlEqual(result.html, '<p>transformed boom</p>');
		module.bad_csp();
	}
});
