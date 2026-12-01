import { defineTest } from '#harness';

const p = '<p>lifecycle_outside_component</p>';

export default defineTest({
	spec: ['context.outside', 'context.create.get', 'context.create.set', 'context.create.has'],
	description: 'getContext, setContext, hasContext, getAllContexts and the get, set and has functions of createContext throw lifecycle_outside_component when called by the module script, outside any component, on the client and during server rendering',
	kind: 'runtime',
	html: p.repeat(7)
});
