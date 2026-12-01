<script>
	let on = $state(false);
</script>

<button onclick={() => (on = !on)}>go</button>
<div class={['base', on && 'on']}></div>
