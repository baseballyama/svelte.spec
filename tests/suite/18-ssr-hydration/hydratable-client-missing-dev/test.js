import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.missing-dev'],
	description: 'In development mode, hydrating a hydratable whose value was not transferred throws hydratable_missing_but_required (hydrate only: the harness does not run the script of the head)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_missing_but_required'
});
