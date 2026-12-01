<script>
	const obj = { then: 1 };
</script>

<p>{#await 42}pending{:then v}then {v}{:catch e}catch{/await}</p>
<p>{#await obj then v}then {v.then}{/await}</p>
<p>{#await null}pending{:then v}then {String(v)}{/await}</p>
<p>{#await 'x'}pending{/await}</p>
<p>{#await 1 catch e}catch{/await}</p>
