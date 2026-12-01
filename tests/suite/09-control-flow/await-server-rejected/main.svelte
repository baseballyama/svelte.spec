<script>
	const promise = Promise.reject(new Error('nope'));
</script>

<p>{#await promise}pending{:then v}{v}{:catch e}{e.message}{/await}</p>
<p>{#await Promise.resolve(1)}pending{:then v}{v}{/await}</p>
<p>{#await Promise.resolve(1) then v}{v}{/await}</p>
