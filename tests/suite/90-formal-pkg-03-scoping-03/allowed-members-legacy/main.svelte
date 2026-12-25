<script>
	import * as i from './x.js';
	const c = {};
	function f() {
		c.x = 1;
		i.x.y = 1;
	}
</script>

<input bind:value={c.v} />
<Foo let:l><button onclick={() => { l.x = 1; }}>x</button>
<input bind:value={l.v} /></Foo>
{#snippet s(p)}<input bind:value={p.v} />{/snippet}
