<svelte:options customElement={{ tag: 'ce-f-p0611-random-4-0', shadow: 'none' }} />

<script>
	import F0 from './F0.svelte';
	import F2 from './F2.svelte';
	import F5 from './F5.svelte';

	export let a = undefined;
	let key0 = null;
	export function setKey(value) {
		key0 = value;
	}
</script>

<F0 x="1" {...$$restProps} />
{#if key0 === 0}<F2 x="1" {...$$props} />{:else if key0 === 1}<F5 x="1" {...$$restProps} />{/if}
