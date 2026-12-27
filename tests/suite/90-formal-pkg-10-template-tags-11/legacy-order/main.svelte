<script>
	const initial = (value) => value;
	let n = initial(1);
	let xs = initial([1, 2]);
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { n = 2; },
		() => { xs = [5]; },
		() => { xs = [5, 6]; n = 3; },
	];
	let step = 0;
</script>

<section>{#if n}{@const a = log('a', b + c)}{@const c = log('c', n)}{@const b = log('b', n * d)}{@const d = log('d', c + 1)}{@const e = log('e', n)}{a}|{b}|{c}|{d}|{e}{/if}{#each xs as x}{@const { p, q } = log('p', { p: r, q: x })}{@const [r] = log('r', [x * n])}<i>{p}{q}{r}</i>{/each}</section>
<button onclick={() => steps[step++]()}>next</button>
