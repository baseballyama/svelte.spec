<script>
	let show = $state(true);
	let n = $state(0);

	let pending = [];
	export const calls = [];

	function load(name, value) {
		const key = `${name}(${value})`;
		calls.push(key);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function set(value, visible = true) {
		n = value;
		show = visible;
	}

	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

{#if show}<i>{#await await load('x', n)}pending{:then v}{v}{/await}</i>{/if}
<p>{n} {await load('y', n)}</p>
