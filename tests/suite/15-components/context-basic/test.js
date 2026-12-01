import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set', 'context.get', 'context.get.missing', 'context.set.returns'],
	description: 'getContext returns the value set by an ancestor (at any depth) with setContext; an unknown key gives undefined; setContext returns its value',
	kind: 'runtime',
	html: '<p>hello undefined</p><span>true</span>'
});
