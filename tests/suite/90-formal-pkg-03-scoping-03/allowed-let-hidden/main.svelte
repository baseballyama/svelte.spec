<script>
	let a = 1;
</script>

<Foo let:a><p slot="s"><button onclick={() => { a = 2; }}>x</button></p></Foo>
<Foo let:a onclick={() => (a = 2)} />
