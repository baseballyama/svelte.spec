<script>
	let el = $state(null);
	let shown = $state([true,false,true]);
	const steps = [[0,false],[2,false],[0,true]];
	let step = 0;
	const next = () => {
		const [k, v] = steps[step++];
		shown[k] = v;
	};
</script>

{#if shown[0]}<div id="e0" bind:this={el}></div>{/if}
{#if shown[1]}<div id="e1" bind:this={el}></div>{/if}
{#if shown[2]}<div id="e2" bind:this={el}></div>{/if}
<button onclick={next}>next</button>
<output>{el ? el.id : 'null'}</output>
