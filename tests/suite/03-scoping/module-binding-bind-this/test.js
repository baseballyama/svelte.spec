import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.module-scope', 'scope.assign.allowed'],
	description: 'bind:this may target a let of the module script. Server mode is omitted because bind:this is not set there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<div>DIV</div>'
});
