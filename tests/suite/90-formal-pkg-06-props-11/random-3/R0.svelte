<svelte:options customElement={{ tag: 'ce-f-p0611-random-3-0' }} />

<script>
	import F0 from './F0.svelte';
	import F4 from './F4.svelte';
	import F7 from './F7.svelte';

	export let a = undefined;
	let key0 = null;
	export function setKey(value) {
		key0 = value;
	}
</script>

<F0 x="1" />
{#if key0 === 0}<F4 {...$$restProps} x="1" />{:else if key0 === 1}<F7 x="1" />{/if}
