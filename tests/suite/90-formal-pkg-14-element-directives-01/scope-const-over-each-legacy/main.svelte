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
	const act = fn('outer');
	const a = {name: 'outer', b: fn('b')};
	const one = fn('one');
	const two = fn('two');
	const obj = {name: 'obj', b: fn('b')};
	const bare = {act: fn('act')};
	const list = [{name: 'x', b: fn('b')}, {name: 'y', b: fn('b')}];
	const holes = [undefined, {name: 'y', b: fn('b')}, null];
</script>

{#each [one] as act}{#if act}{@const act = two}<p id="p" use:act></p>{/if}<p id="q" use:act></p>{/each}
