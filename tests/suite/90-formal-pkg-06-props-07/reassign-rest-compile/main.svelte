<script>
	let { a, ...rest } = $props();
	rest = { x: 1 };
	rest ??= {};
	export function f() {
		[rest] = [{}];
		({ x: rest } = { x: 1 });
		[...rest] = [1];
		rest++;
		for (rest of [1]);
	}
</script>

<p title={rest.x}>{rest}</p>
<button onclick={() => (rest = {})}>x</button>
<input bind:value={rest} />
