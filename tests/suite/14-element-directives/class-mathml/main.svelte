<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<math><mi class="base" class:on class:off={!on}>x</mi></math>
