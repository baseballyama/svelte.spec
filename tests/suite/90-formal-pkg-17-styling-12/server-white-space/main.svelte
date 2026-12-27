<script>
	let x = $state.raw(true);
	const steps = [
		() => {  }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<svelte:head><style>
	h { }  </style></svelte:head>
<div><p>a</p><style>  p { color: {x}; }

</style><b>b</b></div>
{#if x}<div> <style> </style> </div>{/if}
