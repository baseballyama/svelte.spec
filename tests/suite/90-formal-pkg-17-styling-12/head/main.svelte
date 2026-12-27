<script>
	import Child from './Child.svelte';
	let on = $state.raw(true);
	let deep = $state.raw(true);
	const steps = [
		() => {  },
		() => { deep = false; },
		() => { deep = true; },
		() => { on = false; },
		() => { on = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p>a</p><em><style>b { color: rgb(1, 1, 1); }</style></em>
{#if on}<Child {deep} />{/if}
<svelte:head><style>p { color: rgb(1, 1, 1); } {on}</style></svelte:head>
