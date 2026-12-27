<script>
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	export const refs = () => ({ o, other, p, q, r, raw });
	export const ops = {
	0: () => {
		console.debug('x', p, 1, q);
	},
	1: () => {
		console.dir('x', p, 1, q);
	},
	2: () => {
		console.error('x', p, 1, q);
	},
	3: () => {
		console.group('x', p, 1, q);
	},
	4: () => {
		console.groupCollapsed('x', p, 1, q);
	},
	5: () => {
		console.info('x', p, 1, q);
	},
	6: () => {
		console.log('x', p, 1, q);
	},
	7: () => {
		console.trace('x', p, 1, q);
	},
	8: () => {
		console.warn('x', p, 1, q);
	},
	9: () => {
		console.log(raw.inner);
	},
	10: () => {
		console.log(...[1, p]);
	}
	};
</script>
