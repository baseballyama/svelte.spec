import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.function.wrapper', 'context.create.set', 'context.create.get', 'context.create.has', 'context.create.key'],
	description: 'A wrapper function that sets a createContext context before calling the component, mounted from an attachment, provides that context to the instance; another createContext key stays unset (ported from runtime-runes/create-context-programmatic)',
	kind: 'runtime',
	ssrHtml: '<div></div>',
	html: `<div><h1>hello</h1><h2>it's me</h2><h2>or not</h2></div>`
});
