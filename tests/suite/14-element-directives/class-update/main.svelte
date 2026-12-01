<script>
	let on = $state(false);
	let base = $state('a b');
</script>

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (base = 'b c on')}>base</button>
<div class={base} class:on class:b={!on}></div>
