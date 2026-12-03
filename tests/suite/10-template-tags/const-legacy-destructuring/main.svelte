<script>
	let boxes = [{ length: 2, width: 3, height: 4 }];
	let promise = Promise.resolve({ width: 3, height: 4 });
	let failing = Promise.reject({ width: 5, height: 7 });
	let dimension = 'Dimensions';
	let constant = 10;
	function calculate(length, width, height) {
		return {
			twoDimensions: { bottom: length * width },
			threeDimensions: { volume: length * width * height },
			twoDIMENSIONS: { bottom: -1 },
			threeDIMENSIONS: { volume: -1 }
		};
	}
	const th = 'th';
</script>

<button on:click={() => { dimension = 'DIMENSIONS'; constant = 100; }}>change</button>
{#each boxes as { [`leng${th}`]: length, width, height }}
	{@const { [`two${dimension}`]: { bottom }, [`three${dimension}`]: { volume } } = calculate(length, width, height)}
	{@const { 'the-sum': sum, 0: first } = { 'the-sum': length + width, 0: 'z' }}
	{@const [a, ...[b, ...[c]]] = [width * constant, height, width * constant + height]}
	{@const { missing = 'dflt' } = {}}
	<p>{bottom} {volume} {sum} {first} {a}+{b}={c} {missing}</p>
{/each}
{#await promise then { width, height }}
	{@const [w, h] = [width * constant, height]}
	<p>then {w} {h}</p>
{/await}
{#await failing catch { width, height }}
	{@const { area } = { area: width * height * constant }}
	<p>catch {area}</p>
{/await}
