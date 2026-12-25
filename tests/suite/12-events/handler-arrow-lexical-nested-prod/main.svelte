<script>
	let s = $state(true);
	const id = (f) => f;
</script>

<button onclick={s ? () => console.log('click', this === undefined) : null}>x</button>
<p onping={s && (() => console.log('ping', this === undefined))}></p>
<i onping={id(() => console.log('call', this === undefined))}></i>
<b onping={s ? function () { console.log('function', this.nodeName); } : null}></b>
<svelte:window onping={s ? () => console.log('window', this === undefined) : null} />
