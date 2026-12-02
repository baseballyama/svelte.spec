<script>
	let n = 0;
	let log = [];
	function check(name, value) {
		log.push(name);
		return value;
	}
</script>

<button on:click={() => n++}>next</button>
<output>{#if check('a', n === 1)}<b>one</b>{:else if check('b', n > 1)}<i>{n}</i>{:else}<u>zero</u>{/if}</output>
