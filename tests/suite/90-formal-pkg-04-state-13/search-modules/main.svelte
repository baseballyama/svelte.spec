<script>
	import { ops as module_ops } from './module.svelte.js';
	import { ops as plain_ops } from './plain.js';
	const a = { n: 1 };
	const b = { n: 2 };
	const absent = { n: 3 };
	let items = $state([a, b, 5, a]);
	let p = $state(b);
	const list = [b, p, 5];
	export const refs = () => ({ a, b, absent, items, p, list });
	export const ops = { ...module_ops, ...plain_ops,};
</script>
