<script>
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

<div>{#if v}{#each list as item}<p>{#key v} {/key}</p>{/each}{/if}</div>
