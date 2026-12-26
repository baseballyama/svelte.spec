<script>
	let a = $state(0);
	let b = $state(0);
	let c = $state(0);

	let pending = [];
	export const calls = [];

	function load(name, value) {
		const key = `${name}(${value})`;
		calls.push(key);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function set_a_c(value) {
		a = value;
		c = value;
	}
	export function set_b(value) {
		b = value;
	}

	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

<output>{#await await load('x', a ? 9 : b)}pending{:then v}{v}{/await}</output>
<p>{await load('y', c)}</p>
