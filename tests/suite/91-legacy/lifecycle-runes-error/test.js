import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.runes'],
	description: 'beforeUpdate called during the initialization of a runes-mode component throws lifecycle_legacy_only',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'lifecycle_legacy_only'
});
