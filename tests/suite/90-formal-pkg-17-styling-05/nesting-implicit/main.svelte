<p class="a"><b class="c"><i>x</i></b></p>
<q class="a">x</q>
<i><u class="probe">x</u></i>

<style>
	p {
		.c { border-top-style: dotted; }
		> b { border-right-style: dotted; }
		+ q { border-bottom-style: dotted; }
		b { i { border-left-style: dotted; } q { float: left; } }
		.a { clear: both; }
		> i { position: relative; }
		+ b { table-layout: fixed; }
	}
	b, .none-of-it {
		i { vertical-align: top; }
	}
	.probe { outline-style: dotted; }
</style>
