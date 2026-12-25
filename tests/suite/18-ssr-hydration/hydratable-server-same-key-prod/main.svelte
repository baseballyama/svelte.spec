<script>
	import { hydratable } from 'svelte';
	const first = hydratable('k', () => 1);
	const attempt = (fn) => {
		try {
			return 'returned ' + hydratable('k', fn);
		} catch {
			return 'threw';
		}
	};
	const a = attempt(() => {
		throw new Error('boom');
	});
	const b = attempt(() => () => {});
	const c = attempt(() => 1);
</script>

<p>{first}|{a}|{b}|{c}</p>
