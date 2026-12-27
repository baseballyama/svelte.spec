<script>
	let n = 0;
</script>

<div><slot>f{n}<button onclick={() => { n += 1 }}>x</button></slot>|<slot name="x"><u>fx{n}</u></slot>|<slot name="y" /></div>
