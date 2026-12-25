<svelte:options runes />

<script>
	import { text, fail } from './h.js';
	import C7 from './C7.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
</script>

<C7 a={'1'} />{#each ['p', 'q'] as v0}<C10 a={v0} /><i>{v0}</i>{/each}{#if 'y'}<C11 a={'if'} />{:else}<C12 a={'else'} />{/if}{#snippet s13(v0)}<C14 a={v0} />{/snippet}{@render s13('snippet')}<svelte:boundary><C15 a={'gone'} />{fail('x')}{#snippet failed(v0)}<C16 a={text('failed ') + text(v0)} />{/snippet}</svelte:boundary>{#await new Promise(() => {})}<C17 a={'pending'} />{:then v0}{/await}<C18 />
