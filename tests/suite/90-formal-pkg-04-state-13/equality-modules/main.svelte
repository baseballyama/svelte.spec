<script>
	import { ops as module_ops } from './module.svelte.js';
	import { ops as plain_ops } from './plain.js';
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	export const refs = () => ({ o, other, p, q, r, raw });
	export const ops = { ...module_ops, ...plain_ops,};
</script>
