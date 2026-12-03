import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.initial', 'lib.store.tostore.writable', 'lib.store.tostore.server'],
	description: 'set of a toStore store called before its first subscriber writes through the set argument; the first subscriber receives the value of get at subscription time on the client, while on the server the store keeps the value of get at creation (no hydrate mode: the outputs differ by design; ported from runtime-runes/toStore-subscribe)',
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<p>1</p><p>1</p>',
	ssrHtml: '<p>0</p><p>1</p>'
});
