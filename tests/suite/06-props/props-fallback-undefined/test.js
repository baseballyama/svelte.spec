import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.undefined', 'props.server.fallback'],
	description: 'The fallback applies when the prop is absent or undefined, and not for null or other falsy values',
	kind: 'runtime',
	html: '<p>fallback</p><p>fallback</p><p>null</p><p>0</p><p></p><p>given</p>'
});
