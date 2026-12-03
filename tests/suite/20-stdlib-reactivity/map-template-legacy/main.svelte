<script>
	import { SvelteMap, SvelteSet, SvelteDate, SvelteURL } from 'svelte/reactivity';

	const map = new SvelteMap([['a', 1]]);
	const set = new SvelteSet([1]);
	const date = new SvelteDate(0);
	const url = new SvelteURL('https://a.test/x');
	let n = 1;

	function go() {
		n += 1;
		map.set('b', n);
		set.add(n);
		date.setTime(n);
		url.pathname = `/y${n}`;
	}
</script>

<p>{#each [...map] as [k, v]}{k}={v};{/each} {map.size} {[...set].join(',')} {date.getTime()} {url.href}</p>
<button on:click={go}>go</button>
