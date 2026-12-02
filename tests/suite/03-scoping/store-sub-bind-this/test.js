import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.bind'],
	description: 'bind:this to a store subscription sets the store to the element. Server mode is omitted because bind:this is not set there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<div>object</div>'
});
