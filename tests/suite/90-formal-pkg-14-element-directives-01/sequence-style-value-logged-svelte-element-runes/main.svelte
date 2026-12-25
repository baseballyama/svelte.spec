<script>
	const ev = (x) => (console.log(`ev ${x}`), x);
	const text = (x) => (x instanceof Element ? x.id : String(x));
	const fn = (label) =>
		Object.assign(
			function (...args) {
				console.log(`${this?.name ? this.name + '.' : ''}${label}(${args.map(text).join()})`);
			},
			{ toString: () => label }
		);
	const t = 'one';
	const u = 'two';
	const z = 0;
	const n = null;
	const red = 'red';
	const blue = 'blue';
	const f = fn('f');
	const g = fn('g');
</script>

<svelte:element this={'div'} id="h" style="top: 1px" style:color={ev(red), ev(blue)}></svelte:element>
