<script>
	let w = $state(0);
	let f = $state(false);
	let h = $state(0);
</script>

<math bind:clientWidth={w}><mi>x</mi></math>
<my-element bind:focused={f} bind:offsetHeight={h}></my-element>
