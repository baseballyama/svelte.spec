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

<div id="h" use:f={ev(t), ev(u)} class:on={z, t} {@attach ev(f), g} style:color={red, blue} use:g={u, t}></div>
<p id="p" class:on={t, z} use:f={ev(u), t}></p>
