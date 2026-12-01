import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.create', 'context.create.set', 'context.create.get', 'context.create.has'],
	description: 'createContext returns a getter, a setter and a has function for a fresh key: the setter sets and returns the value, the getter and has function see it in descendants',
	kind: 'runtime',
	html: '<span>false true</span><p>true Bob 1</p>'
});
