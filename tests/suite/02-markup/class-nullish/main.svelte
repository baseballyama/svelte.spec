<script>
	let c = $state('a');
</script>

<button onclick={() => (c = c === 'a' ? null : c === null ? '' : 'a')}>go</button>
<div class={c}></div><span class={undefined}></span>
