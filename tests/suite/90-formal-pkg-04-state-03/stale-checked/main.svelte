<script>
	const id = (x) => x;
	const o = $state({ m: {}, i: 1 });
	const plain = { n: 1 };
</script>

<button onclick={() => id(o.f = {})}>x</button>
<button onclick={() => { const x = (o.g = []); }}>x</button>
<button onclick={() => { return (o.h ??= {}); }}>x</button>
<button onclick={function () { return (o.i ||= {}); }}>x</button>
<button onclick={() => id(o.m ??= {})}>x</button>
<button onclick={() => id(o.r = 1)}>x</button>
<button onclick={() => id(plain.n = {})}>x</button>
<button onclick={() => (o.q = {})}>x</button>
