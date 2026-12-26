<script>
	let props = $props();
	props = { x: 1 };
	props ??= {};
	export function f() {
		[props] = [{}];
		({ x: props } = { x: 1 });
		[...props] = [1];
		props++;
		for (props of [1]);
	}
</script>

<p title={props.x}>{props}</p>
<button onclick={() => (props = {})}>x</button>
<input bind:value={props} />
