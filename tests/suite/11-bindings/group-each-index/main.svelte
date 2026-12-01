<script>
	let questions = $state([
		{ q: 'x', answer: 'no' },
		{ q: 'y', answer: 'yes' }
	]);
</script>

{#each questions as question}
	<p>
		<input type="radio" bind:group={question.answer} value="yes" />
		<input type="radio" bind:group={question.answer} value="no" />
	</p>
{/each}
<output>{questions.map((q) => q.answer).join(',')}</output>
