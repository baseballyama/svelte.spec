<script>
	const value = { a: 1, 'b-c': 2, 3: 'three', nested: [[4, 5], { d: 6 }], rest1: 7, rest2: 8 };
	const key = 'a';
	const list = [1, [2, 3, 4], undefined];
</script>

<p>{#await value then { [key]: computed, 'b-c': quoted, 3: numeric }}{computed}:{quoted}:{numeric}{/await}</p>
<p>{#await value then { nested: [[x, ...xs], { d, e = d * 2 }] }}{x}:{xs.join()}:{d}:{e}{/await}</p>
<p>{#await value then { a, ...others }}{a}:{Object.keys(others).join()}{/await}</p>
<p>{#await list then [one, [, ...tail], missing = 'dflt']}{one}:{tail.join()}:{missing}{/await}</p>
<p>{#await Promise.resolve(list)}…{:then [first]}{first}{/await}</p>
