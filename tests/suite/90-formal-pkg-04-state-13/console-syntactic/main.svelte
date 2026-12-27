<script>
	const o = { n: 1 };
	const other = { n: 1 };
	let p = $state(o);
	let q = $state(o);
	let r = $state(other);
	let raw = $state.raw({ inner: p });
	const log = 'log';
	const host = console;
	export const refs = () => ({ o, other, p, q, r, raw, log, host });
	export const ops = {
	0: () => {
		console['log'](p);
	},
	1: () => {
		console[log](p);
	},
	2: () => {
		host.log(p);
	},
	3: () => {
		console.table(p);
	},
	4: () => {
		console[('log')](p);
	},
	5: () => {
		const write = console.log;
		write(p);
	},
	6: () => {
		const console = host;
		console.log(p);
	}
	};
</script>
