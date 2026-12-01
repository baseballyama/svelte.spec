<script>
	let obj = { x: 1 };
	let fn = () => {};
	let n = 1;
</script>

<button on:click={() => (obj.x += 1)}>mutate</button>
<button on:click={() => (obj = obj)}>reassign</button>
<button on:click={() => (fn = fn)}>fn</button>
<button on:click={() => (n = n)}>n</button>
<p>{#key obj}<span>{obj.x}</span>{/key}</p>
<p>{#key fn}<span>f</span>{/key}</p>
<p>{#key n}<span>{n}</span>{/key}</p>
