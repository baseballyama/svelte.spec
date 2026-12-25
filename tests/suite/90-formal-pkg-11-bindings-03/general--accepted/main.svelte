<script>
	let v = $state();
</script>

<svelte:window bind:focused={v} bind:this={v} />
<svelte:document bind:focused={v} bind:this={v} />
<svelte:body bind:focused={v} bind:this={v} bind:clientHeight={v} bind:offsetWidth={v} />
<svelte:element this={"p"} bind:focused={v} bind:this={v} bind:offsetWidth={v} />
<my-element bind:contentRect={v} bind:offsetWidth={v} bind:this={v}></my-element>
<svg><g bind:focused={v} bind:borderBoxSize={v} /></svg>
<math><mi bind:clientWidth={v} bind:offsetWidth={v} bind:this={v}>x</mi></math>
