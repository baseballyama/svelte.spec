<script>
	const obj = {};
	const s = 'text';
	let count = $state(0);
</script>

<svelte:window onping={s} />
<button id="a" onclick={obj.missing.x}>a</button>
<button id="b" onclick={s}>b</button>
<button id="c" onclick={count++}>c</button>
<p onping={s}></p>
