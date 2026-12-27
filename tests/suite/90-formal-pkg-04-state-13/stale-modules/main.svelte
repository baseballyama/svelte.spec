<script>
	import { ops as module_ops } from './module.svelte.js';
	import { ops as plain_ops } from './plain.js';
	const plain = { x: null };
	const key = 'k';
	let o = $state({ n: 0, zero: 0, set: {} });
	let p = $state({ n: 1 });
	export const refs = () => ({ plain, key, o, p });
	export const ops = { ...module_ops, ...plain_ops,};
</script>
