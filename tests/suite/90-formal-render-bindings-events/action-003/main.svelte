<script>
	let p = $state.raw(2);
	const act = (node, param) => {
		console.log('call');
		return {
			update: (v) => console.log('update ' + JSON.stringify(v)),
			destroy: () => console.log('destroy')
		};
	};
	const steps = [() => (p = "a"), () => (p = { id: 1 }), () => (p = { id: 2 }), () => (p = "a"), () => (p = 0), () => (p = "b")];
	let step = 0;
	let show = $state(true);
</script>

{#if show}<div use:act={p}></div>{/if}
<button onclick={() => steps[step++]()}>next</button>
<button onclick={() => (show = false)}>hide</button>
