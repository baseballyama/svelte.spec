<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	const uid = $props.id();
	script('root', uid);
</script>

<p id={uid} title={v.a}>id-{uid}</p><C1 /><C5 />{#if v.yes}<C8 />{/if}{#if v.other}<C10 />{:else}<C11 />{/if}<C12 />
