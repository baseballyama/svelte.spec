<script>
	let show = $state(false);
	let n = $state(0);

	let pending = [];
	export const calls = [];

	function load(name, value) {
		const key = `${name}(${value})`;
		calls.push(key);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function open(value) {
		show = true;
		n = value;
	}
	export function set_n(value) {
		n = value;
	}

	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

<b>{n}</b>
{#if show}<u>{await load('x', n)}</u>{/if}
