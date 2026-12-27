<script>
	import { f, handler, log, source, str } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
</script>

<main>out {#if true}{f('t', {}, () => source.a)}{/if}<p>{#if true}{f('u', {}, () => source.b)}{/if}<b>b</b></p>{#if f('c', { is: '1' }, () => source.a)}<u>yes</u><C1 />{:else}<s>no</s>{/if}<C2 /><button data-code onclick={() => log(f('out-click', {}, () => source.a))}>go</button>{#snippet other()}not rendered{/snippet}</main><main><svelte:boundary>bare {#if true}{f('t', {}, () => source.a)}{/if}<p>{#if true}{f('u', {}, () => source.b)}{/if}<b>b</b></p>{#if f('c', { is: '1' }, () => source.a)}<u>yes</u><C3 />{:else}<s>no</s>{/if}<C4 /><button data-code onclick={() => log(f('bare-click', {}, () => source.a))}>go</button>{#snippet other()}not rendered{/snippet}</svelte:boundary></main><main>[<svelte:boundary onerror={handler('h')}>{#snippet failed(error)}<i>no {str(error)}</i>{/snippet}in {#if true}{f('t', {}, () => source.a)}{/if}<p>{#if true}{f('u', {}, () => source.b)}{/if}<b>b</b></p>{#if f('c', { is: '1' }, () => source.a)}<u>yes</u><C5 />{:else}<s>no</s>{/if}<C6 /><button data-code onclick={() => log(f('in-click', {}, () => source.a))}>go</button>{#snippet other()}not rendered{/snippet}{#snippet pending()}no{/snippet}</svelte:boundary>]</main><svelte:boundary onerror={'junk'} failed={'junk'}><svelte:boundary>nested {#if true}{f('t', {}, () => source.a)}{/if}<p>{#if true}{f('u', {}, () => source.b)}{/if}<b>b</b></p>{#if f('c', { is: '1' }, () => source.a)}<u>yes</u><C7 />{:else}<s>no</s>{/if}<C8 /><button data-code onclick={() => log(f('nested-click', {}, () => source.a))}>go</button>{#snippet other()}not rendered{/snippet}</svelte:boundary></svelte:boundary>
