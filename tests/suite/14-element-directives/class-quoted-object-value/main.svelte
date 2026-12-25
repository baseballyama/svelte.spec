<script>
	let list = $state.raw(['a', 'b']);
	let rest = {};
</script>

<button onclick={() => (list = ['c', 'd'])}>change</button>
<p class="{list}" class:x={true}></p>
<p class={list} class:x={true}></p>
<p {...rest} class="{list}" class:x={true}></p>
