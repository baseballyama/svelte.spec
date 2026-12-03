<script>
	let p = $state.raw({ id: 1 });
	const act = (node, param) => {
		console.log('call');
		return {
			
			destroy: () => console.log('destroy')
		};
	};
	const steps = [() => (p = 2), () => (p = 0), () => (p = "a"), () => (p = "b"), () => (p = 1)];
	let step = 0;
	let show = $state(true);
</script>

{#if show}<div use:act={p}></div>{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>hide</button>
